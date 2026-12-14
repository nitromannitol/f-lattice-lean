import FLatticePaper.Tiles.LSlotFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the short L entry of sign `-` at a `1` exit against the faces of
the Q slot it replaces (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LSlotTestsOneMinus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LSlotFrame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r true prev (decide (orientation true prev ≠ 1)) false i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (j : Fin 4) :=
  (shape r true prev (decide (orientation true prev ≠ 1)) false 4).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r true sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 5, (shape r true prev (decide (orientation true prev ≠ 1)) false i.val).lattice r (orientation true prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 5) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 5) (j : Fin 4) : ((shape r true prev (decide (orientation true prev ≠ 1)) false i.val).line r par sec j).valid := by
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
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact5 {r : Register} (b0 : No r 1 false 0 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact6 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact7 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact8 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact9 {r : Register} (b0 : Frame r 1 false 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact10 {r : Register} (b0 : No r 1 false 0 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1) + 2 * r.n) < 1 ∨ r.S + r.T < r.X - r.T + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact11 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact12 {r : Register} (b0 : No r 1 false 0 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact13 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact14 {r : Register} (b0 : Frame r 1 false 0) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 1 0

private theorem fact15 {r : Register} (b0 : No r 1 false 0 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact16 {r : Register} (b0 : No r 1 false 0 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact17 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact18 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact19 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact20 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact21 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact22 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact23 {r : Register} (b0 : No r 1 false 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact24 {r : Register} (b0 : No r 1 false 0 1) :
    2 * (r.S + r.T) < r.Y - (r.M + -1) + 2 * r.n ∨ 0 < r.X - r.T + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact25 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact26 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact27 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 1) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact29 {r : Register} (b0 : No r 1 false 0 2) :
    r.X < r.T ∨ r.Y + 1 < r.M := by
  normalize_fact b0 5

private theorem fact30 {r : Register} (b0 : Yes r 1 false 0 1) :
    -1 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact31 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact32 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n < 4 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (-r.d + -r.n) + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact33 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ r.M + 2 * (r.S + r.T) + -2 + 1 ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact34 {r : Register} (b0 : No r 1 false 0 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact36 {r : Register} (b0 : Yes r 1 false 0 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact37 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact38 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact39 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - (r.M + -1 + r.M) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact40 {r : Register} (b0 : Frame r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact41 {r : Register} (b0 : Yes r 1 false 0 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact42 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact43 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact44 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact45 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact46 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact47 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact48 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact49 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact50 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact51 {r : Register} (b0 : No r 1 false 1 0) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact52 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact53 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact54 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact55 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact56 {r : Register} (b0 : Frame r 1 false 1) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) < r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d := by
  normalize_fact gap b0 0 1 0 0 1

private theorem fact57 {r : Register} (b0 : No r 1 false 1 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1) + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X - r.T + r.d + 1 := by
  normalize_fact b0 6

private theorem fact58 {r : Register} (b0 : No r 1 false 1 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1) + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X - r.T + r.d + 1 := by
  normalize_fact b0 7

private theorem fact59 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact60 {r : Register} (b0 : Frame r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact61 {r : Register} (b0 : No r 1 false 1 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact62 {r : Register} (b0 : Frame r 1 false 1) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 1 0

private theorem fact63 {r : Register} (b0 : No r 1 false 1 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact64 {r : Register} (b0 : No r 1 false 1 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact65 {r : Register} (b0 : Frame r 1 false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact66 {r : Register} (b0 : Frame r 1 false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact67 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact68 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact69 {r : Register} (b0 : No r 1 false 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact71 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact72 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ r.M + 2 * (r.S + r.T) + -2 + 1 ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact73 {r : Register} (b0 : Yes r 1 false 1 1) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact74 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact75 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact76 {r : Register} (b0 : No r 1 false 1 2) :
    r.X < r.T ∨ r.Y + 1 < r.M := by
  normalize_fact b0 5

private theorem fact77 {r : Register} (b0 : Yes r 1 false 1 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ∨ r.n + r.d + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact78 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 2 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact79 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact80 {r : Register} (b0 : No r 1 false 1 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact81 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact82 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact83 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact84 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact85 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact86 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact87 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 < r.Y - (r.M + -1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact88 {r : Register} (b0 : Yes r 1 false 1 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact89 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact90 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact91 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact92 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact93 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact94 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact95 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact96 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact97 {r : Register} (b0 : No r 1 false 2 0) :
    r.Y - (r.M + -1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact98 {r : Register} (b0 : Yes r 1 false 2 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact99 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact100 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact101 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact102 {r : Register} (b0 : Frame r 1 false 2) :
    r.M < r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) < r.M ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d ≤ r.S ∨ r.S + r.M ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.d := by
  normalize_fact gap b0 0 1 0 0 1

private theorem fact103 {r : Register} (b0 : No r 1 false 2 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1) + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X - r.T + r.d + 1 := by
  normalize_fact b0 6

private theorem fact104 {r : Register} (b0 : No r 1 false 2 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1) + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X - r.T + r.d + 1 := by
  normalize_fact b0 7

private theorem fact105 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact106 {r : Register} (b0 : No r 1 false 2 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact107 {r : Register} (b0 : Frame r 1 false 2) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 1 0

private theorem fact108 {r : Register} (b0 : No r 1 false 2 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact109 {r : Register} (b0 : No r 1 false 2 3) :
    r.S + r.T - (r.X - r.T + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M + -1) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact110 {r : Register} (b0 : Frame r 1 false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact111 {r : Register} (b0 : Frame r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact112 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact113 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact114 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact115 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact116 {r : Register} (b0 : No r 1 false 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact117 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact118 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact119 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 - r.M < 1 + r.X ∨ r.M + 2 * (r.S + r.T) + -2 + 1 ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact120 {r : Register} (b0 : Yes r 1 false 2 1) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d + r.n) + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact121 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact122 {r : Register} (b0 : No r 1 false 2 2) :
    r.X < r.T ∨ r.Y + 1 < r.M := by
  normalize_fact b0 5

private theorem fact123 {r : Register} (b0 : Yes r 1 false 2 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n ∨ r.n + r.d + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact124 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact125 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) < 4 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.d + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact126 {r : Register} (b0 : No r 1 false 2 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact127 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact128 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact129 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact130 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact131 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact132 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 < r.Y - (r.M + -1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact133 {r : Register} (b0 : Yes r 1 false 2 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact134 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact135 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact136 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.X ≤ r.T + r.n + (r.T + -1 + (r.M - r.T)) := by
  normalize_fact b0 3 0

private theorem fact137 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact138 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact139 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact140 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact141 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact142 {r : Register} (b0 : No r 1 true 0 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact143 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact144 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact145 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact146 {r : Register} (b0 : No r 1 true 0 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1)) < 1 ∨ r.S + r.T < r.X - r.T + 1 := by
  normalize_fact b0 6

private theorem fact147 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact148 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact149 {r : Register} (b0 : No r 1 true 0 3) :
    r.S + r.T - (r.X - r.T + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact150 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact151 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact152 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact153 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact154 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact155 {r : Register} (b0 : No r 1 true 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1)) := by
  normalize_fact b0 0

private theorem fact156 {r : Register} (b0 : No r 1 true 0 1) :
    2 * (r.S + r.T) < r.Y - (r.M + -1) ∨ 0 < r.X - r.T + 1 := by
  normalize_fact b0 5

private theorem fact157 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact158 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact159 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact160 {r : Register} (b0 : Yes r 1 true 0 1) :
    -2 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y + 2 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact161 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 4 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact162 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 3 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact163 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 2 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact164 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < 1 + r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact165 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact166 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact167 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - r.T + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + -1 - r.Y + 2 * (r.S + r.T) := by
  normalize_fact b0 4

private theorem fact168 {r : Register} (b0 : No r 1 true 0 2) :
    r.X - r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + -1 - r.Y := by
  normalize_fact b0 5

private theorem fact169 {r : Register} (b0 : Yes r 1 true 0 1) :
    -1 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact170 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 3 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -(3 * r.T) := by
  normalize_fact b0 1 2

private theorem fact171 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 2 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 1 3

private theorem fact172 {r : Register} (b0 : Yes r 1 true 0 1) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y + 2 * r.T ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact173 {r : Register} (b0 : Frame r 1 true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact174 {r : Register} (b0 : No r 1 true 0 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact175 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact176 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact177 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact178 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact179 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact180 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact181 {r : Register} (b0 : Yes r 1 true 0 2) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact182 {r : Register} (b0 : Yes r 1 true 0 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact183 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact184 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact185 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact186 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact187 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact188 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact189 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact190 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact191 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact192 {r : Register} (b0 : No r 1 true 1 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact193 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact194 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact195 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact196 {r : Register} (b0 : No r 1 true 1 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1)) < 1 ∨ r.S + r.T < r.X - r.T + 1 := by
  normalize_fact b0 6

private theorem fact197 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact198 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact199 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact200 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact201 {r : Register} (b0 : No r 1 true 1 3) :
    r.S + r.T - (r.X - r.T + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact202 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact203 {r : Register} (b0 : Frame r 1 true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact204 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact205 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact206 {r : Register} (b0 : Frame r 1 true 1) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact207 {r : Register} (b0 : No r 1 true 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1)) := by
  normalize_fact b0 0

private theorem fact208 {r : Register} (b0 : No r 1 true 1 1) :
    2 * (r.S + r.T) < r.Y - (r.M + -1) ∨ 0 < r.X - r.T + 1 := by
  normalize_fact b0 5

private theorem fact209 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact210 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact211 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact212 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n < r.T ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact213 {r : Register} (b0 : Frame r 1 true 1) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact214 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact215 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - r.T + (r.d + -r.n) < -1 ∨ 2 * r.d < r.M + -1 - r.Y + 2 * (r.S + r.T) := by
  normalize_fact b0 4

private theorem fact216 {r : Register} (b0 : No r 1 true 1 2) :
    r.X - r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + -1 - r.Y := by
  normalize_fact b0 5

private theorem fact217 {r : Register} (b0 : Yes r 1 true 1 1) :
    -1 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact218 {r : Register} (b0 : Yes r 1 true 1 1) :
    -2 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y + 2 * (2 * r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact219 {r : Register} (b0 : Yes r 1 true 1 1) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ∨ r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y + 2 * r.T ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact220 {r : Register} (b0 : No r 1 true 1 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact221 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact222 {r : Register} (b0 : Yes r 1 true 1 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact223 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact224 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact225 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact226 {r : Register} (b0 : Yes r 1 true 1 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact227 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact228 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact229 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact230 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact231 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact232 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact233 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact234 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact235 {r : Register} (b0 : No r 1 true 2 0) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact236 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact237 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact238 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact239 {r : Register} (b0 : No r 1 true 2 1) :
    2 * (r.S + r.T) - (r.Y - (r.M + -1)) < 1 ∨ r.S + r.T < r.X - r.T + 1 := by
  normalize_fact b0 6

private theorem fact240 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact241 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - r.T + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact242 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact243 {r : Register} (b0 : Frame r 1 true 2) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.d ≤ r.M ∨ 2 * r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.d := by
  normalize_fact gap b0 0 3 0 1 0

private theorem fact244 {r : Register} (b0 : No r 1 true 2 3) :
    r.S + r.T - (r.X - r.T + (r.d + -r.n)) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1) + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact245 {r : Register} (b0 : No r 1 true 2 3) :
    r.S + r.T - (r.X - r.T + (r.d + -r.n)) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M + -1) + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact246 {r : Register} (b0 : Frame r 1 true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact247 {r : Register} (b0 : Frame r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact248 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact249 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact250 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact251 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact252 {r : Register} (b0 : No r 1 true 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1)) := by
  normalize_fact b0 0

private theorem fact253 {r : Register} (b0 : No r 1 true 2 1) :
    2 * (r.S + r.T) < r.Y - (r.M + -1) ∨ 0 < r.X - r.T + 1 := by
  normalize_fact b0 5

private theorem fact254 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact255 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) < 2 * r.T ∨ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact256 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact257 {r : Register} (b0 : Yes r 1 true 2 1) :
    1 < r.T - (r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n)) ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.d + 1 ≤ 2 * r.T := by
  normalize_fact b0 3 6

private theorem fact258 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact259 {r : Register} (b0 : No r 1 true 2 2) :
    r.X - r.T + r.n < 0 ∨ 0 < r.n + r.d + (r.M + -1 - r.Y) := by
  normalize_fact b0 5

private theorem fact260 {r : Register} (b0 : Yes r 1 true 2 1) :
    -2 < r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) ∨ r.M + -1 + (r.T + r.T) - r.T + 1 - r.M - r.X + 2 * r.T ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact261 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact262 {r : Register} (b0 : Yes r 1 true 2 1) :
    -1 < r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ∨ r.n + r.d + (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T - r.Y) ≤ -(2 * r.T) := by
  normalize_fact b0 2 4

private theorem fact263 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact264 {r : Register} (b0 : Frame r 1 true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact265 {r : Register} (b0 : No r 1 true 2 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact266 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact267 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact268 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact269 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact270 {r : Register} (b0 : Yes r 1 true 2 2) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + r.T ≤ r.d := by
  normalize_fact b0 0 4

private theorem fact271 {r : Register} (b0 : Yes r 1 true 2 3) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact272 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + r.n := by
  normalize_fact b0 2 0

private theorem fact273 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact274 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M + -1 + (2 * r.T - r.M) + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact275 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact276 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact277 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact278 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact279 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact280 {r : Register} (b0 : No r (-1) false 0 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact281 {r : Register} (b0 : Yes r (-1) false 0 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact282 {r : Register} (b0 : Yes r (-1) false 0 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact283 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact284 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact285 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact286 {r : Register} (b0 : Frame r (-1) false 0) :
    1 - r.T - r.S + r.M < r.X ∨ r.X < 1 - r.T - r.S + r.M ∨ r.Y ≤ 2 * (r.S + r.T) - 1 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact287 {r : Register} (b0 : Frame r (-1) false 0) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) + 2 * r.n ∨ r.Y - (r.M - 1) + 2 * r.n < 2 * (r.S + r.T) ∨ r.M + (r.X - (r.M - r.S - r.T) + (-r.d + -r.n)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact288 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact289 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1) + 2 * r.n) < 1 ∨ r.S + r.T < 1 - (r.X - (r.M - r.S - r.T) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact290 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact291 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X - (r.M - r.S - r.T) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact292 {r : Register} (b0 : No r (-1) false 0 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact293 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact294 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact295 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact296 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact297 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact298 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact299 {r : Register} (b0 : No r (-1) false 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact300 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 2

private theorem fact301 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 4

private theorem fact302 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.M + 1 - r.T - 1 < 1 + r.X ∨ 2 * r.T + r.Y ≤ r.M + 2 * (r.S + r.T) - 1 - 2 * r.T := by
  normalize_fact b0 2 4

private theorem fact303 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.M + 1 - r.T - 1 < r.X ∨ r.Y ≤ r.M + 2 * (r.S + r.T) - 1 - 2 * r.T := by
  normalize_fact b0 2 5

private theorem fact304 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact305 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X - (r.M + 1 - r.T - 1) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact306 {r : Register} (b0 : No r (-1) false 0 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact307 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact308 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact309 {r : Register} (b0 : No r (-1) false 0 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + -r.n) < -1 ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact310 {r : Register} (b0 : No r (-1) false 0 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact311 {r : Register} (b0 : Yes r (-1) false 0 1) :
    1 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ∨ r.X - (r.M + 1 - r.T - 1) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact312 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) := by
  normalize_fact b0 1 1

private theorem fact313 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X - (r.M + 1 - r.T - 1) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact314 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact315 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact316 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact317 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact318 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (r.M - 1 + r.M) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact319 {r : Register} (b0 : Yes r (-1) false 0 2) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact320 {r : Register} (b0 : Frame r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact321 {r : Register} (b0 : Yes r (-1) false 0 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact322 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact323 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact324 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.Y - (2 * r.T + r.M) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact325 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact326 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact327 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact328 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact329 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact330 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact331 {r : Register} (b0 : No r (-1) false 1 0) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact332 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact333 {r : Register} (b0 : Yes r (-1) false 1 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact334 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact335 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact336 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact337 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X - (r.M - r.S - r.T) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact338 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact339 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact340 {r : Register} (b0 : No r (-1) false 1 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact341 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact342 {r : Register} (b0 : Frame r (-1) false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact343 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact344 {r : Register} (b0 : Frame r (-1) false 1) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact345 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact346 {r : Register} (b0 : Frame r (-1) false 1) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact347 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact348 {r : Register} (b0 : No r (-1) false 1 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1) + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X - (r.M - r.S - r.T) + r.d) + r.S := by
  normalize_fact b0 4

private theorem fact349 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1 3

private theorem fact350 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1 4

private theorem fact351 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.M + 1 - r.T - 1 < r.X ∨ r.Y ≤ r.M + 2 * (r.S + r.T) - 1 - 2 * r.T := by
  normalize_fact b0 2 5

private theorem fact352 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact353 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact354 {r : Register} (b0 : No r (-1) false 1 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact355 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact356 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact357 {r : Register} (b0 : No r (-1) false 1 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + -r.n) < -1 ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact358 {r : Register} (b0 : No r (-1) false 1 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact359 {r : Register} (b0 : Yes r (-1) false 1 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n ∨ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact360 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X - (r.M + 1 - r.T - 1) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact361 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X - (r.M + 1 - r.T - 1) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact362 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact363 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact364 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact365 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact366 {r : Register} (b0 : Yes r (-1) false 1 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact367 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.Y - (2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact368 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact369 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact370 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact371 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact372 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact373 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact374 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact375 {r : Register} (b0 : No r (-1) false 2 0) :
    r.Y - (r.M - 1) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact376 {r : Register} (b0 : Yes r (-1) false 2 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact377 {r : Register} (b0 : Yes r (-1) false 2 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact378 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact379 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact380 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact381 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact382 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X - (r.M - r.S - r.T) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) := by
  normalize_fact b0 6

private theorem fact383 {r : Register} (b0 : No r (-1) false 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact384 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact385 {r : Register} (b0 : Frame r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact386 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact387 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact388 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact389 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact390 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact391 {r : Register} (b0 : No r (-1) false 2 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1) + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X - (r.M - r.S - r.T) + r.d) + r.S := by
  normalize_fact b0 4

private theorem fact392 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1 3

private theorem fact393 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1 4

private theorem fact394 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.M + 1 - r.T - 1 < r.X ∨ r.Y ≤ r.M + 2 * (r.S + r.T) - 1 - 2 * r.T := by
  normalize_fact b0 2 5

private theorem fact395 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact396 {r : Register} (b0 : No r (-1) false 2 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact397 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact398 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact399 {r : Register} (b0 : No r (-1) false 2 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + -r.n) < -1 ∨ r.Y - (r.M - 1) + (r.d + r.n) < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact400 {r : Register} (b0 : No r (-1) false 2 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact401 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n ∨ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact402 {r : Register} (b0 : Yes r (-1) false 2 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n ∨ r.X - (r.M + 1 - r.T - 1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact403 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1 1

private theorem fact404 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) + r.d := by
  normalize_fact b0 1 2

private theorem fact405 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X - (r.M + 1 - r.T - 1) < 2 + r.T + r.n ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact406 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X - (r.M + 1 - r.T - 1) < 1 + r.T + r.n ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact407 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact408 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact409 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact410 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact411 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact412 {r : Register} (b0 : Yes r (-1) false 2 2) :
    0 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact413 {r : Register} (b0 : Yes r (-1) false 2 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact414 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - (2 * r.T + r.M) + (r.d - r.n) ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact415 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.M - r.T + 1 + (r.T - r.M) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact416 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact417 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact418 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact419 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact420 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact421 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact422 {r : Register} (b0 : No r (-1) true 0 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact423 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact424 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact425 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact426 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact427 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact428 {r : Register} (b0 : Frame r (-1) true 0) :
    0 < r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ r.M ∨ 2 * r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 0 2 0 1 0

private theorem fact429 {r : Register} (b0 : Frame r (-1) true 0) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.Y - (r.M - 1) < 2 * (r.S + r.T) ∨ r.M + (r.X - (r.M - r.S - r.T)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.S - r.T) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact430 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.X - (r.M - r.S - r.T) < 1 := by
  normalize_fact b0 5

private theorem fact431 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1)) < 1 ∨ r.S + r.T < 1 - (r.X - (r.M - r.S - r.T)) := by
  normalize_fact b0 6

private theorem fact432 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact433 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact434 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact435 {r : Register} (b0 : No r (-1) true 0 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact436 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact437 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact438 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact439 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact440 {r : Register} (b0 : No r (-1) true 0 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact441 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 3

private theorem fact442 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 4

private theorem fact443 {r : Register} (b0 : Yes r (-1) true 0 1) :
    1 < r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact444 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact445 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact446 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact447 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact448 {r : Register} (b0 : No r (-1) true 0 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact449 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact450 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact451 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact452 {r : Register} (b0 : Frame r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact453 {r : Register} (b0 : No r (-1) true 0 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.Y - (r.M - 1) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact454 {r : Register} (b0 : Yes r (-1) true 0 1) :
    1 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ∨ r.X - (r.M + 1 - r.T - 1) + r.d ≤ r.T := by
  normalize_fact b0 0 6

private theorem fact455 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 1

private theorem fact456 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 2

private theorem fact457 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact458 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact459 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact460 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact461 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ -(4 * r.T) := by
  normalize_fact b0 0 1

private theorem fact462 {r : Register} (b0 : Yes r (-1) true 0 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact463 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact464 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact465 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact466 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact467 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact468 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact469 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact470 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact471 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact472 {r : Register} (b0 : No r (-1) true 1 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact473 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact474 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact475 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact476 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact477 {r : Register} (b0 : Frame r (-1) true 1) :
    0 < r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ r.M ∨ 2 * r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 0 2 0 1 0

private theorem fact478 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.Y - (r.M - 1) < 2 * (r.S + r.T) ∨ r.M + (r.X - (r.M - r.S - r.T)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.S - r.T) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact479 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.X - (r.M - r.S - r.T) < 1 := by
  normalize_fact b0 5

private theorem fact480 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1)) < 1 ∨ r.S + r.T < 1 - (r.X - (r.M - r.S - r.T)) := by
  normalize_fact b0 6

private theorem fact481 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact482 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact483 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y - (r.M - 1) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact484 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact485 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact486 {r : Register} (b0 : No r (-1) true 1 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact487 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact488 {r : Register} (b0 : Frame r (-1) true 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact489 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact490 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact491 {r : Register} (b0 : No r (-1) true 1 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact492 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact493 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 3 + 2 * r.T ∨ 3 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 2

private theorem fact494 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 4

private theorem fact495 {r : Register} (b0 : Yes r (-1) true 1 1) :
    1 < r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d ≤ 2 * r.T := by
  normalize_fact b0 2 6

private theorem fact496 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact497 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact498 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact499 {r : Register} (b0 : No r (-1) true 1 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact500 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact501 {r : Register} (b0 : No r (-1) true 1 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.Y - (r.M - 1) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact502 {r : Register} (b0 : Yes r (-1) true 1 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ∨ r.X - (r.M + 1 - r.T - 1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact503 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 3

private theorem fact504 {r : Register} (b0 : Yes r (-1) true 1 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact505 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact506 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact507 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact508 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact509 {r : Register} (b0 : Yes r (-1) true 1 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact510 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact511 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact512 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact513 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact514 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact515 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact516 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact517 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact518 {r : Register} (b0 : No r (-1) true 2 0) :
    r.Y - (r.M - 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact519 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact520 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact521 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact522 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact523 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact524 {r : Register} (b0 : Frame r (-1) true 2) :
    0 < r.X - (1 - r.T - r.S + r.M) + r.n ∨ r.X - (1 - r.T - r.S + r.M) + r.n < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + (-r.d - r.n) := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact525 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.Y - (r.M - 1) < 2 * (r.S + r.T) ∨ r.M + (r.X - (r.M - r.S - r.T)) ≤ 1 ∨ 1 ≤ r.X - (r.M - r.S - r.T) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact526 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * (r.S + r.T) < r.Y - (r.M - 1) ∨ r.X - (r.M - r.S - r.T) < 1 := by
  normalize_fact b0 5

private theorem fact527 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * (r.S + r.T) - (r.Y - (r.M - 1)) < 1 ∨ r.S + r.T < 1 - (r.X - (r.M - r.S - r.T)) := by
  normalize_fact b0 6

private theorem fact528 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact529 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X - (r.M - r.S - r.T) + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact530 {r : Register} (b0 : No r (-1) true 2 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact531 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact532 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact533 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact534 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact535 {r : Register} (b0 : No r (-1) true 2 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1)) := by
  normalize_fact b0 0

private theorem fact536 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 2 + 2 * r.T ∨ 2 * r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 3

private theorem fact537 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) < 1 + 2 * r.T ∨ r.T + 1 ≤ r.X - (r.M + 1 - r.T - 1) := by
  normalize_fact b0 1 4

private theorem fact538 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 < r.X - (r.M + 1 - r.T - 1) + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact539 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact540 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 4 + r.T ∨ 4 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact541 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 3 + r.T ∨ 3 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact542 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 2 + r.T ∨ 2 * (2 * r.T) + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact543 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact544 {r : Register} (b0 : No r (-1) true 2 2) :
    r.X - (r.M - r.S - r.T) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact545 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y ≤ 2 * r.T + 4 + (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact546 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + r.n := by
  normalize_fact b0 2 0

private theorem fact547 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact548 {r : Register} (b0 : No r (-1) true 2 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + (r.d + -r.n)) < -1 ∨ r.Y - (r.M - 1) + 2 * r.d < 2 * (r.S + r.T) + 1 := by
  normalize_fact b0 4

private theorem fact549 {r : Register} (b0 : No r (-1) true 2 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + (r.d + -r.n) ∨ r.Y - (r.M - 1) + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact550 {r : Register} (b0 : Yes r (-1) true 2 1) :
    0 < r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) ∨ r.X - (r.M + 1 - r.T - 1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact551 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) < 1 + r.T ∨ 2 * r.T + 1 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact552 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact553 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact554 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact555 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact556 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact557 {r : Register} (b0 : Yes r (-1) true 2 3) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact558 {r : Register} (b0 : Yes r (-1) true 2 3) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n := by
  normalize_fact b0 2 0

private theorem fact559 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact560 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y ≤ 2 * r.S - r.M + 4 + (2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem cell_p00_0_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n; have f6 := fact6 q; have f7 := fact7 q; have f8 := fact8 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 1) : False := by
  have f0 := fact9 h; have f1 := fact2 h; have f2 := fact4 h; have f3 := fact10 n
  have f4 := fact11 q; have f5 := fact8 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact12 n; have f6 := fact6 q; have f7 := fact11 q; have f8 := fact7 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 3) : False := by
  have f0 := fact13 h; have f1 := fact1 h; have f2 := fact3 h; have f3 := fact4 h
  have f4 := fact14 h; have f5 := fact15 n; have f6 := fact16 n; have f7 := fact6 q
  have f8 := fact11 q; have f9 := fact7 q; have f10 := fact8 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 0) : False := by
  have f0 := fact17 h; have f1 := fact18 h; have f2 := fact5 n; have f3 := fact19 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 1) : False := by
  have f0 := fact20 h; have f1 := fact21 h; have f2 := fact0 h; have f3 := fact13 h
  have f4 := fact1 h; have f5 := fact22 h; have f6 := fact2 h; have f7 := fact3 h
  have f8 := fact4 h; have f9 := fact17 h; have f10 := fact18 h; have f11 := fact23 n
  have f12 := fact24 n; have f13 := fact10 n; have f14 := fact25 q; have f15 := fact26 q
  have f16 := fact27 q; have f17 := fact28 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact22 h
  have f4 := fact2 h; have f5 := fact3 h; have f6 := fact4 h; have f7 := fact17 h
  have f8 := fact12 n; have f9 := fact29 n; have f10 := fact30 q; have f11 := fact31 q
  have f12 := fact32 q; have f13 := fact25 q; have f14 := fact27 q; have f15 := fact33 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 3) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact17 h; have f6 := fact34 n; have f7 := fact19 q
  have f8 := fact31 q; have f9 := fact35 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 0) : False := by
  have f0 := fact13 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact5 n; have f5 := fact36 q; have f6 := fact37 q; have f7 := fact38 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 1) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact23 n; have f7 := fact39 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact29 n; have f6 := fact36 q; have f7 := fact37 q
  have f8 := fact38 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 3) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact34 n; have f7 := fact36 q
  have f8 := fact39 q; have f9 := fact38 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 0) : False := by
  have f0 := fact21 h; have f1 := fact40 h; have f2 := fact13 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact5 n; have f7 := fact41 q
  have f8 := fact42 q; have f9 := fact43 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 1) : False := by
  have f0 := fact13 h; have f1 := fact9 h; have f2 := fact2 h; have f3 := fact4 h
  have f4 := fact23 n; have f5 := fact44 q; have f6 := fact42 q; have f7 := fact43 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 2) : False := by
  have f0 := fact0 h; have f1 := fact13 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact4 h; have f5 := fact12 n; have f6 := fact42 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact34 n; have f6 := fact41 q; have f7 := fact44 q; have f8 := fact43 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r false 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p00_0_0 h q n
    · exact cell_p00_0_1 h q n
    · exact cell_p00_0_2 h q n
    · exact cell_p00_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p00_1_0 h q n
    · exact cell_p00_1_1 h q n
    · exact cell_p00_1_2 h q n
    · exact cell_p00_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p00_2_0 h q n
    · exact cell_p00_2_1 h q n
    · exact cell_p00_2_2 h q n
    · exact cell_p00_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p00_3_0 h q n
    · exact cell_p00_3_1 h q n
    · exact cell_p00_3_2 h q n
    · exact cell_p00_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 0) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact48 h
  have f4 := fact49 h; have f5 := fact50 h; have f6 := fact51 n; have f7 := fact52 q
  have f8 := fact53 q; have f9 := fact54 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 1) : False := by
  have f0 := fact47 h; have f1 := fact55 h; have f2 := fact49 h; have f3 := fact50 h
  have f4 := fact56 h; have f5 := fact57 n; have f6 := fact58 n; have f7 := fact59 q
  have f8 := fact53 q; have f9 := fact54 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 2) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact48 h
  have f4 := fact49 h; have f5 := fact50 h; have f6 := fact60 h; have f7 := fact61 n
  have f8 := fact52 q; have f9 := fact59 q; have f10 := fact53 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 3) : False := by
  have f0 := fact47 h; have f1 := fact55 h; have f2 := fact49 h; have f3 := fact50 h
  have f4 := fact62 h; have f5 := fact63 n; have f6 := fact64 n; have f7 := fact52 q
  have f8 := fact59 q; have f9 := fact53 q; have f10 := fact54 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 0) : False := by
  have f0 := fact65 h; have f1 := fact66 h; have f2 := fact51 n; have f3 := fact67 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 1) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact55 h
  have f4 := fact68 h; have f5 := fact48 h; have f6 := fact49 h; have f7 := fact65 h
  have f8 := fact69 n; have f9 := fact57 n; have f10 := fact70 q; have f11 := fact71 q
  have f12 := fact72 q; have f13 := fact73 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 2) : False := by
  have f0 := fact45 h; have f1 := fact74 h; have f2 := fact75 h; have f3 := fact46 h
  have f4 := fact47 h; have f5 := fact55 h; have f6 := fact68 h; have f7 := fact48 h
  have f8 := fact49 h; have f9 := fact50 h; have f10 := fact65 h; have f11 := fact61 n
  have f12 := fact76 n; have f13 := fact77 q; have f14 := fact78 q; have f15 := fact79 q
  have f16 := fact70 q; have f17 := fact71 q; have f18 := fact72 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 3) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact55 h
  have f4 := fact68 h; have f5 := fact48 h; have f6 := fact49 h; have f7 := fact65 h
  have f8 := fact60 h; have f9 := fact80 n; have f10 := fact67 q; have f11 := fact81 q
  have f12 := fact82 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 0) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact55 h
  have f4 := fact68 h; have f5 := fact48 h; have f6 := fact49 h; have f7 := fact51 n
  have f8 := fact83 q; have f9 := fact84 q; have f10 := fact85 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 1) : False := by
  have f0 := fact75 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact55 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact50 h; have f7 := fact69 n
  have f8 := fact86 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 2) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact55 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact50 h; have f7 := fact60 h
  have f8 := fact76 n; have f9 := fact87 q; have f10 := fact84 q; have f11 := fact85 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 3) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact55 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact50 h; have f7 := fact80 n
  have f8 := fact83 q; have f9 := fact86 q; have f10 := fact85 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 0) : False := by
  have f0 := fact75 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact55 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact50 h; have f7 := fact51 n
  have f8 := fact88 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 1) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact55 h
  have f4 := fact68 h; have f5 := fact48 h; have f6 := fact49 h; have f7 := fact69 n
  have f8 := fact89 q; have f9 := fact90 q; have f10 := fact91 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 2) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact55 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact61 n; have f7 := fact90 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 3) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 h; have f3 := fact68 h
  have f4 := fact48 h; have f5 := fact49 h; have f6 := fact50 h; have f7 := fact80 n
  have f8 := fact88 q; have f9 := fact89 q; have f10 := fact91 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r false 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p01_0_0 h q n
    · exact cell_p01_0_1 h q n
    · exact cell_p01_0_2 h q n
    · exact cell_p01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p01_1_0 h q n
    · exact cell_p01_1_1 h q n
    · exact cell_p01_1_2 h q n
    · exact cell_p01_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p01_2_0 h q n
    · exact cell_p01_2_1 h q n
    · exact cell_p01_2_2 h q n
    · exact cell_p01_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p01_3_0 h q n
    · exact cell_p01_3_1 h q n
    · exact cell_p01_3_2 h q n
    · exact cell_p01_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 0) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact97 n; have f6 := fact98 q; have f7 := fact99 q
  have f8 := fact100 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 1) : False := by
  have f0 := fact92 h; have f1 := fact101 h; have f2 := fact94 h; have f3 := fact96 h
  have f4 := fact102 h; have f5 := fact103 n; have f6 := fact104 n; have f7 := fact105 q
  have f8 := fact99 q; have f9 := fact100 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 2) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact106 n; have f6 := fact98 q; have f7 := fact105 q
  have f8 := fact99 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 3) : False := by
  have f0 := fact92 h; have f1 := fact101 h; have f2 := fact94 h; have f3 := fact96 h
  have f4 := fact107 h; have f5 := fact108 n; have f6 := fact109 n; have f7 := fact105 q
  have f8 := fact99 q; have f9 := fact100 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 0) : False := by
  have f0 := fact110 h; have f1 := fact111 h; have f2 := fact97 n; have f3 := fact112 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 1) : False := by
  have f0 := fact113 h; have f1 := fact92 h; have f2 := fact93 h; have f3 := fact101 h
  have f4 := fact114 h; have f5 := fact94 h; have f6 := fact95 h; have f7 := fact115 h
  have f8 := fact110 h; have f9 := fact116 n; have f10 := fact103 n; have f11 := fact117 q
  have f12 := fact118 q; have f13 := fact119 q; have f14 := fact120 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 2) : False := by
  have f0 := fact113 h; have f1 := fact92 h; have f2 := fact93 h; have f3 := fact101 h
  have f4 := fact121 h; have f5 := fact94 h; have f6 := fact95 h; have f7 := fact96 h
  have f8 := fact115 h; have f9 := fact110 h; have f10 := fact106 n; have f11 := fact122 n
  have f12 := fact112 q; have f13 := fact123 q; have f14 := fact124 q; have f15 := fact125 q
  have f16 := fact117 q; have f17 := fact118 q; have f18 := fact119 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 3) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact101 h; have f3 := fact94 h
  have f4 := fact95 h; have f5 := fact110 h; have f6 := fact126 n; have f7 := fact112 q
  have f8 := fact124 q; have f9 := fact127 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 0) : False := by
  have f0 := fact101 h; have f1 := fact121 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact97 n; have f5 := fact128 q; have f6 := fact129 q; have f7 := fact130 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 1) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact101 h; have f3 := fact94 h
  have f4 := fact95 h; have f5 := fact96 h; have f6 := fact116 n; have f7 := fact131 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 2) : False := by
  have f0 := fact92 h; have f1 := fact101 h; have f2 := fact94 h; have f3 := fact96 h
  have f4 := fact122 n; have f5 := fact132 q; have f6 := fact129 q; have f7 := fact130 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 3) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact101 h; have f3 := fact94 h
  have f4 := fact95 h; have f5 := fact96 h; have f6 := fact126 n; have f7 := fact128 q
  have f8 := fact131 q; have f9 := fact130 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 0) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact101 h; have f3 := fact94 h
  have f4 := fact95 h; have f5 := fact96 h; have f6 := fact97 n; have f7 := fact133 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 1) : False := by
  have f0 := fact101 h; have f1 := fact121 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact116 n; have f5 := fact134 q; have f6 := fact135 q; have f7 := fact136 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 2) : False := by
  have f0 := fact93 h; have f1 := fact101 h; have f2 := fact121 h; have f3 := fact94 h
  have f4 := fact95 h; have f5 := fact106 n; have f6 := fact135 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 3) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact126 n; have f6 := fact133 q; have f7 := fact134 q
  have f8 := fact136 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r false 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p02_0_0 h q n
    · exact cell_p02_0_1 h q n
    · exact cell_p02_0_2 h q n
    · exact cell_p02_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p02_1_0 h q n
    · exact cell_p02_1_1 h q n
    · exact cell_p02_1_2 h q n
    · exact cell_p02_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p02_2_0 h q n
    · exact cell_p02_2_1 h q n
    · exact cell_p02_2_2 h q n
    · exact cell_p02_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p02_3_0 h q n
    · exact cell_p02_3_1 h q n
    · exact cell_p02_3_2 h q n
    · exact cell_p02_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 0) : False := by
  have f0 := fact137 h; have f1 := fact138 h; have f2 := fact139 h; have f3 := fact140 h
  have f4 := fact141 h; have f5 := fact142 n; have f6 := fact143 q; have f7 := fact144 q
  have f8 := fact145 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 1) : False := by
  have f0 := fact138 h; have f1 := fact141 h; have f2 := fact146 n; have f3 := fact147 q
  have f4 := fact145 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 2) : False := by
  have f0 := fact137 h; have f1 := fact138 h; have f2 := fact139 h; have f3 := fact140 h
  have f4 := fact141 h; have f5 := fact148 n; have f6 := fact143 q; have f7 := fact147 q
  have f8 := fact144 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 3) : False := by
  have f0 := fact137 h; have f1 := fact138 h; have f2 := fact139 h; have f3 := fact141 h
  have f4 := fact149 n; have f5 := fact147 q; have f6 := fact145 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 0) : False := by
  have f0 := fact150 h; have f1 := fact151 h; have f2 := fact142 n; have f3 := fact152 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 1) : False := by
  have f0 := fact137 h; have f1 := fact153 h; have f2 := fact138 h; have f3 := fact154 h
  have f4 := fact139 h; have f5 := fact140 h; have f6 := fact141 h; have f7 := fact150 h
  have f8 := fact151 h; have f9 := fact155 n; have f10 := fact156 n; have f11 := fact146 n
  have f12 := fact152 q; have f13 := fact157 q; have f14 := fact158 q; have f15 := fact159 q
  have f16 := fact160 q; have f17 := fact161 q; have f18 := fact162 q; have f19 := fact163 q
  have f20 := fact164 q; have f21 := fact165 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 2) : False := by
  have f0 := fact166 h; have f1 := fact137 h; have f2 := fact153 h; have f3 := fact138 h
  have f4 := fact154 h; have f5 := fact139 h; have f6 := fact140 h; have f7 := fact141 h
  have f8 := fact150 h; have f9 := fact151 h; have f10 := fact148 n; have f11 := fact167 n
  have f12 := fact168 n; have f13 := fact169 q; have f14 := fact170 q; have f15 := fact171 q
  have f16 := fact157 q; have f17 := fact159 q; have f18 := fact160 q; have f19 := fact172 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 3) : False := by
  have f0 := fact137 h; have f1 := fact153 h; have f2 := fact138 h; have f3 := fact139 h
  have f4 := fact141 h; have f5 := fact150 h; have f6 := fact173 h; have f7 := fact174 n
  have f8 := fact152 q; have f9 := fact175 q; have f10 := fact176 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 0) : False := by
  have f0 := fact137 h; have f1 := fact153 h; have f2 := fact138 h; have f3 := fact139 h
  have f4 := fact141 h; have f5 := fact142 n; have f6 := fact177 q; have f7 := fact178 q
  have f8 := fact179 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 1) : False := by
  have f0 := fact153 h; have f1 := fact138 h; have f2 := fact140 h; have f3 := fact141 h
  have f4 := fact173 h; have f5 := fact155 n; have f6 := fact180 q; have f7 := fact178 q
  have f8 := fact179 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 2) : False := by
  have f0 := fact166 h; have f1 := fact153 h; have f2 := fact138 h; have f3 := fact154 h
  have f4 := fact140 h; have f5 := fact141 h; have f6 := fact151 h; have f7 := fact148 n
  have f8 := fact168 n; have f9 := fact181 q; have f10 := fact178 q; have f11 := fact179 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 3) : False := by
  have f0 := fact137 h; have f1 := fact153 h; have f2 := fact138 h; have f3 := fact139 h
  have f4 := fact140 h; have f5 := fact141 h; have f6 := fact174 n; have f7 := fact177 q
  have f8 := fact180 q; have f9 := fact179 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 0) : False := by
  have f0 := fact153 h; have f1 := fact138 h; have f2 := fact140 h; have f3 := fact141 h
  have f4 := fact142 n; have f5 := fact182 q; have f6 := fact183 q; have f7 := fact184 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 1) : False := by
  have f0 := fact137 h; have f1 := fact153 h; have f2 := fact138 h; have f3 := fact139 h
  have f4 := fact141 h; have f5 := fact155 n; have f6 := fact185 q; have f7 := fact183 q
  have f8 := fact184 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 2) : False := by
  have f0 := fact137 h; have f1 := fact153 h; have f2 := fact138 h; have f3 := fact139 h
  have f4 := fact141 h; have f5 := fact148 n; have f6 := fact183 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 3) : False := by
  have f0 := fact137 h; have f1 := fact138 h; have f2 := fact139 h; have f3 := fact140 h
  have f4 := fact141 h; have f5 := fact174 n; have f6 := fact182 q; have f7 := fact185 q
  have f8 := fact184 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r true 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p10_0_0 h q n
    · exact cell_p10_0_1 h q n
    · exact cell_p10_0_2 h q n
    · exact cell_p10_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p10_1_0 h q n
    · exact cell_p10_1_1 h q n
    · exact cell_p10_1_2 h q n
    · exact cell_p10_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p10_2_0 h q n
    · exact cell_p10_2_1 h q n
    · exact cell_p10_2_2 h q n
    · exact cell_p10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p10_3_0 h q n
    · exact cell_p10_3_1 h q n
    · exact cell_p10_3_2 h q n
    · exact cell_p10_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 0) : False := by
  have f0 := fact186 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact189 h
  have f4 := fact190 h; have f5 := fact191 h; have f6 := fact192 n; have f7 := fact193 q
  have f8 := fact194 q; have f9 := fact195 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 1) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact196 n; have f5 := fact197 q; have f6 := fact195 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 2) : False := by
  have f0 := fact198 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact199 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact200 n
  have f8 := fact193 q; have f9 := fact197 q; have f10 := fact194 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 3) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact201 n; have f5 := fact197 q; have f6 := fact195 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 0) : False := by
  have f0 := fact202 h; have f1 := fact203 h; have f2 := fact192 n; have f3 := fact204 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 1) : False := by
  have f0 := fact186 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact205 h
  have f4 := fact206 h; have f5 := fact199 h; have f6 := fact189 h; have f7 := fact190 h
  have f8 := fact191 h; have f9 := fact202 h; have f10 := fact203 h; have f11 := fact207 n
  have f12 := fact208 n; have f13 := fact196 n; have f14 := fact209 q; have f15 := fact210 q
  have f16 := fact211 q; have f17 := fact212 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 2) : False := by
  have f0 := fact213 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact205 h; have f5 := fact206 h; have f6 := fact199 h; have f7 := fact189 h
  have f8 := fact190 h; have f9 := fact191 h; have f10 := fact202 h; have f11 := fact203 h
  have f12 := fact214 h; have f13 := fact200 n; have f14 := fact215 n; have f15 := fact216 n
  have f16 := fact217 q; have f17 := fact209 q; have f18 := fact211 q; have f19 := fact218 q
  have f20 := fact219 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 3) : False := by
  have f0 := fact186 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact205 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact202 h
  have f8 := fact220 n; have f9 := fact221 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 0) : False := by
  have f0 := fact198 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact205 h
  have f4 := fact199 h; have f5 := fact189 h; have f6 := fact190 h; have f7 := fact192 n
  have f8 := fact222 q; have f9 := fact223 q; have f10 := fact224 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 1) : False := by
  have f0 := fact186 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact205 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact207 n
  have f8 := fact225 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 2) : False := by
  have f0 := fact186 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact205 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact216 n; have f7 := fact222 q
  have f8 := fact223 q; have f9 := fact224 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 3) : False := by
  have f0 := fact198 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact205 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact220 n
  have f8 := fact222 q; have f9 := fact225 q; have f10 := fact224 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 0) : False := by
  have f0 := fact186 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact205 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact192 n
  have f8 := fact226 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 1) : False := by
  have f0 := fact198 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact205 h
  have f4 := fact199 h; have f5 := fact189 h; have f6 := fact190 h; have f7 := fact207 n
  have f8 := fact227 q; have f9 := fact228 q; have f10 := fact229 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 2) : False := by
  have f0 := fact198 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact205 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact200 n; have f7 := fact228 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 3) : False := by
  have f0 := fact186 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact205 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact191 h; have f7 := fact202 h
  have f8 := fact220 n; have f9 := fact229 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r true 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p11_0_0 h q n
    · exact cell_p11_0_1 h q n
    · exact cell_p11_0_2 h q n
    · exact cell_p11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p11_1_0 h q n
    · exact cell_p11_1_1 h q n
    · exact cell_p11_1_2 h q n
    · exact cell_p11_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p11_2_0 h q n
    · exact cell_p11_2_1 h q n
    · exact cell_p11_2_2 h q n
    · exact cell_p11_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p11_3_0 h q n
    · exact cell_p11_3_1 h q n
    · exact cell_p11_3_2 h q n
    · exact cell_p11_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 0) : False := by
  have f0 := fact230 h; have f1 := fact231 h; have f2 := fact232 h; have f3 := fact233 h
  have f4 := fact234 h; have f5 := fact235 n; have f6 := fact236 q; have f7 := fact237 q
  have f8 := fact238 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 1) : False := by
  have f0 := fact230 h; have f1 := fact232 h; have f2 := fact239 n; have f3 := fact240 q
  have f4 := fact238 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 2) : False := by
  have f0 := fact230 h; have f1 := fact231 h; have f2 := fact232 h; have f3 := fact233 h
  have f4 := fact234 h; have f5 := fact241 n; have f6 := fact236 q; have f7 := fact240 q
  have f8 := fact237 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 3) : False := by
  have f0 := fact231 h; have f1 := fact242 h; have f2 := fact233 h; have f3 := fact234 h
  have f4 := fact243 h; have f5 := fact244 n; have f6 := fact245 n; have f7 := fact240 q
  have f8 := fact237 q; have f9 := fact238 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 0) : False := by
  have f0 := fact246 h; have f1 := fact247 h; have f2 := fact235 n; have f3 := fact248 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 1) : False := by
  have f0 := fact249 h; have f1 := fact230 h; have f2 := fact231 h; have f3 := fact242 h
  have f4 := fact250 h; have f5 := fact232 h; have f6 := fact233 h; have f7 := fact234 h
  have f8 := fact251 h; have f9 := fact246 h; have f10 := fact247 h; have f11 := fact252 n
  have f12 := fact253 n; have f13 := fact239 n; have f14 := fact254 q; have f15 := fact255 q
  have f16 := fact256 q; have f17 := fact257 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 2) : False := by
  have f0 := fact249 h; have f1 := fact230 h; have f2 := fact231 h; have f3 := fact242 h
  have f4 := fact258 h; have f5 := fact232 h; have f6 := fact233 h; have f7 := fact234 h
  have f8 := fact246 h; have f9 := fact247 h; have f10 := fact241 n; have f11 := fact259 n
  have f12 := fact260 q; have f13 := fact261 q; have f14 := fact254 q; have f15 := fact256 q
  have f16 := fact262 q; have f17 := fact263 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 3) : False := by
  have f0 := fact231 h; have f1 := fact242 h; have f2 := fact250 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact246 h; have f6 := fact264 h; have f7 := fact265 n
  have f8 := fact248 q; have f9 := fact261 q; have f10 := fact263 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 0) : False := by
  have f0 := fact230 h; have f1 := fact231 h; have f2 := fact242 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact235 n; have f6 := fact266 q; have f7 := fact267 q
  have f8 := fact268 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 1) : False := by
  have f0 := fact230 h; have f1 := fact242 h; have f2 := fact232 h; have f3 := fact234 h
  have f4 := fact252 n; have f5 := fact269 q; have f6 := fact267 q; have f7 := fact268 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 2) : False := by
  have f0 := fact230 h; have f1 := fact242 h; have f2 := fact232 h; have f3 := fact234 h
  have f4 := fact241 n; have f5 := fact259 n; have f6 := fact270 q; have f7 := fact267 q
  have f8 := fact268 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 3) : False := by
  have f0 := fact230 h; have f1 := fact231 h; have f2 := fact242 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact234 h; have f6 := fact265 n; have f7 := fact266 q
  have f8 := fact269 q; have f9 := fact268 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 0) : False := by
  have f0 := fact230 h; have f1 := fact242 h; have f2 := fact232 h; have f3 := fact234 h
  have f4 := fact235 n; have f5 := fact271 q; have f6 := fact272 q; have f7 := fact273 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 1) : False := by
  have f0 := fact230 h; have f1 := fact231 h; have f2 := fact242 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact252 n; have f6 := fact274 q; have f7 := fact272 q
  have f8 := fact273 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 2) : False := by
  have f0 := fact231 h; have f1 := fact242 h; have f2 := fact250 h; have f3 := fact232 h
  have f4 := fact233 h; have f5 := fact241 n; have f6 := fact272 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 3) : False := by
  have f0 := fact230 h; have f1 := fact231 h; have f2 := fact232 h; have f3 := fact233 h
  have f4 := fact234 h; have f5 := fact265 n; have f6 := fact271 q; have f7 := fact274 q
  have f8 := fact273 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) false i.val).contains r true 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) false 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p12_0_0 h q n
    · exact cell_p12_0_1 h q n
    · exact cell_p12_0_2 h q n
    · exact cell_p12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p12_1_0 h q n
    · exact cell_p12_1_1 h q n
    · exact cell_p12_1_2 h q n
    · exact cell_p12_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p12_2_0 h q n
    · exact cell_p12_2_1 h q n
    · exact cell_p12_2_2 h q n
    · exact cell_p12_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p12_3_0 h q n
    · exact cell_p12_3_1 h q n
    · exact cell_p12_3_2 h q n
    · exact cell_p12_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 0) : False := by
  have f0 := fact275 h; have f1 := fact276 h; have f2 := fact277 h; have f3 := fact278 h
  have f4 := fact279 h; have f5 := fact280 n; have f6 := fact281 q; have f7 := fact282 q
  have f8 := fact283 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 1) : False := by
  have f0 := fact284 h; have f1 := fact285 h; have f2 := fact278 h; have f3 := fact286 h
  have f4 := fact287 h; have f5 := fact288 n; have f6 := fact289 n; have f7 := fact281 q
  have f8 := fact290 q; have f9 := fact282 q; have f10 := fact283 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 2) : False := by
  have f0 := fact276 h; have f1 := fact279 h; have f2 := fact291 n; have f3 := fact290 q
  have f4 := fact282 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 3) : False := by
  have f0 := fact275 h; have f1 := fact276 h; have f2 := fact277 h; have f3 := fact278 h
  have f4 := fact279 h; have f5 := fact292 n; have f6 := fact281 q; have f7 := fact290 q
  have f8 := fact283 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 0) : False := by
  have f0 := fact293 h; have f1 := fact294 h; have f2 := fact280 n; have f3 := fact295 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 1) : False := by
  have f0 := fact296 h; have f1 := fact275 h; have f2 := fact284 h; have f3 := fact276 h
  have f4 := fact297 h; have f5 := fact277 h; have f6 := fact278 h; have f7 := fact279 h
  have f8 := fact293 h; have f9 := fact294 h; have f10 := fact298 h; have f11 := fact299 n
  have f12 := fact288 n; have f13 := fact295 q; have f14 := fact300 q; have f15 := fact301 q
  have f16 := fact302 q; have f17 := fact303 q; have f18 := fact304 q; have f19 := fact305 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 2) : False := by
  have f0 := fact275 h; have f1 := fact284 h; have f2 := fact276 h; have f3 := fact277 h
  have f4 := fact279 h; have f5 := fact293 h; have f6 := fact306 n; have f7 := fact295 q
  have f8 := fact307 q; have f9 := fact308 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 3) : False := by
  have f0 := fact275 h; have f1 := fact284 h; have f2 := fact276 h; have f3 := fact285 h
  have f4 := fact277 h; have f5 := fact278 h; have f6 := fact279 h; have f7 := fact293 h
  have f8 := fact294 h; have f9 := fact292 n; have f10 := fact309 n; have f11 := fact310 n
  have f12 := fact311 q; have f13 := fact307 q; have f14 := fact312 q; have f15 := fact304 q
  have f16 := fact305 q; have f17 := fact313 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 0) : False := by
  have f0 := fact284 h; have f1 := fact314 h; have f2 := fact277 h; have f3 := fact279 h
  have f4 := fact280 n; have f5 := fact315 q; have f6 := fact316 q; have f7 := fact317 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 1) : False := by
  have f0 := fact275 h; have f1 := fact284 h; have f2 := fact276 h; have f3 := fact277 h
  have f4 := fact278 h; have f5 := fact279 h; have f6 := fact299 n; have f7 := fact318 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 2) : False := by
  have f0 := fact275 h; have f1 := fact284 h; have f2 := fact276 h; have f3 := fact277 h
  have f4 := fact278 h; have f5 := fact279 h; have f6 := fact306 n; have f7 := fact315 q
  have f8 := fact318 q; have f9 := fact316 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 3) : False := by
  have f0 := fact275 h; have f1 := fact276 h; have f2 := fact285 h; have f3 := fact277 h
  have f4 := fact279 h; have f5 := fact294 h; have f6 := fact292 n; have f7 := fact310 n
  have f8 := fact319 q; have f9 := fact317 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 0) : False := by
  have f0 := fact296 h; have f1 := fact320 h; have f2 := fact284 h; have f3 := fact277 h
  have f4 := fact278 h; have f5 := fact279 h; have f6 := fact280 n; have f7 := fact321 q
  have f8 := fact322 q; have f9 := fact323 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 1) : False := by
  have f0 := fact284 h; have f1 := fact314 h; have f2 := fact277 h; have f3 := fact279 h
  have f4 := fact299 n; have f5 := fact324 q; have f6 := fact322 q; have f7 := fact323 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 2) : False := by
  have f0 := fact275 h; have f1 := fact276 h; have f2 := fact277 h; have f3 := fact278 h
  have f4 := fact279 h; have f5 := fact306 n; have f6 := fact321 q; have f7 := fact324 q
  have f8 := fact322 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 3) : False := by
  have f0 := fact275 h; have f1 := fact284 h; have f2 := fact276 h; have f3 := fact277 h
  have f4 := fact279 h; have f5 := fact292 n; have f6 := fact323 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r false 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m00_0_0 h q n
    · exact cell_m00_0_1 h q n
    · exact cell_m00_0_2 h q n
    · exact cell_m00_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m00_1_0 h q n
    · exact cell_m00_1_1 h q n
    · exact cell_m00_1_2 h q n
    · exact cell_m00_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m00_2_0 h q n
    · exact cell_m00_2_1 h q n
    · exact cell_m00_2_2 h q n
    · exact cell_m00_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m00_3_0 h q n
    · exact cell_m00_3_1 h q n
    · exact cell_m00_3_2 h q n
    · exact cell_m00_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 0) : False := by
  have f0 := fact325 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact328 h
  have f4 := fact329 h; have f5 := fact330 h; have f6 := fact331 n; have f7 := fact332 q
  have f8 := fact333 q; have f9 := fact334 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 1) : False := by
  have f0 := fact326 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact335 n; have f5 := fact336 q; have f6 := fact333 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 2) : False := by
  have f0 := fact326 h; have f1 := fact327 h; have f2 := fact328 h; have f3 := fact329 h
  have f4 := fact337 n; have f5 := fact336 q; have f6 := fact333 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 3) : False := by
  have f0 := fact338 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact328 h
  have f4 := fact329 h; have f5 := fact330 h; have f6 := fact339 h; have f7 := fact340 n
  have f8 := fact332 q; have f9 := fact336 q; have f10 := fact334 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 0) : False := by
  have f0 := fact341 h; have f1 := fact342 h; have f2 := fact331 n; have f3 := fact343 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 1) : False := by
  have f0 := fact344 h; have f1 := fact325 h; have f2 := fact326 h; have f3 := fact327 h
  have f4 := fact345 h; have f5 := fact346 h; have f6 := fact328 h; have f7 := fact329 h
  have f8 := fact330 h; have f9 := fact341 h; have f10 := fact342 h; have f11 := fact347 n
  have f12 := fact348 n; have f13 := fact335 n; have f14 := fact349 q; have f15 := fact350 q
  have f16 := fact351 q; have f17 := fact352 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 2) : False := by
  have f0 := fact338 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact345 h
  have f4 := fact353 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact341 h
  have f8 := fact339 h; have f9 := fact354 n; have f10 := fact343 q; have f11 := fact355 q
  have f12 := fact356 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 3) : False := by
  have f0 := fact344 h; have f1 := fact325 h; have f2 := fact326 h; have f3 := fact327 h
  have f4 := fact345 h; have f5 := fact353 h; have f6 := fact328 h; have f7 := fact329 h
  have f8 := fact330 h; have f9 := fact341 h; have f10 := fact342 h; have f11 := fact339 h
  have f12 := fact340 n; have f13 := fact357 n; have f14 := fact358 n; have f15 := fact359 q
  have f16 := fact349 q; have f17 := fact352 q; have f18 := fact360 q; have f19 := fact361 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 0) : False := by
  have f0 := fact338 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact345 h
  have f4 := fact353 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact331 n
  have f8 := fact362 q; have f9 := fact363 q; have f10 := fact364 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 1) : False := by
  have f0 := fact325 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact345 h
  have f4 := fact328 h; have f5 := fact329 h; have f6 := fact330 h; have f7 := fact347 n
  have f8 := fact365 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 2) : False := by
  have f0 := fact338 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact345 h
  have f4 := fact328 h; have f5 := fact329 h; have f6 := fact330 h; have f7 := fact354 n
  have f8 := fact362 q; have f9 := fact365 q; have f10 := fact363 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 3) : False := by
  have f0 := fact325 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact345 h
  have f4 := fact328 h; have f5 := fact329 h; have f6 := fact358 n; have f7 := fact362 q
  have f8 := fact363 q; have f9 := fact364 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 0) : False := by
  have f0 := fact325 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact345 h
  have f4 := fact328 h; have f5 := fact329 h; have f6 := fact330 h; have f7 := fact331 n
  have f8 := fact366 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 1) : False := by
  have f0 := fact338 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact345 h
  have f4 := fact353 h; have f5 := fact328 h; have f6 := fact329 h; have f7 := fact347 n
  have f8 := fact367 q; have f9 := fact368 q; have f10 := fact369 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 2) : False := by
  have f0 := fact338 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact353 h
  have f4 := fact328 h; have f5 := fact329 h; have f6 := fact330 h; have f7 := fact354 n
  have f8 := fact366 q; have f9 := fact367 q; have f10 := fact368 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 3) : False := by
  have f0 := fact338 h; have f1 := fact326 h; have f2 := fact327 h; have f3 := fact345 h
  have f4 := fact328 h; have f5 := fact329 h; have f6 := fact340 n; have f7 := fact369 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r false 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m01_0_0 h q n
    · exact cell_m01_0_1 h q n
    · exact cell_m01_0_2 h q n
    · exact cell_m01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m01_1_0 h q n
    · exact cell_m01_1_1 h q n
    · exact cell_m01_1_2 h q n
    · exact cell_m01_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m01_2_0 h q n
    · exact cell_m01_2_1 h q n
    · exact cell_m01_2_2 h q n
    · exact cell_m01_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m01_3_0 h q n
    · exact cell_m01_3_1 h q n
    · exact cell_m01_3_2 h q n
    · exact cell_m01_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 0) : False := by
  have f0 := fact370 h; have f1 := fact371 h; have f2 := fact372 h; have f3 := fact373 h
  have f4 := fact374 h; have f5 := fact375 n; have f6 := fact376 q; have f7 := fact377 q
  have f8 := fact378 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 1) : False := by
  have f0 := fact379 h; have f1 := fact372 h; have f2 := fact373 h; have f3 := fact380 n
  have f4 := fact381 q; have f5 := fact377 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 2) : False := by
  have f0 := fact370 h; have f1 := fact372 h; have f2 := fact382 n; have f3 := fact381 q
  have f4 := fact377 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 3) : False := by
  have f0 := fact370 h; have f1 := fact371 h; have f2 := fact372 h; have f3 := fact373 h
  have f4 := fact374 h; have f5 := fact383 n; have f6 := fact376 q; have f7 := fact381 q
  have f8 := fact378 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 0) : False := by
  have f0 := fact384 h; have f1 := fact385 h; have f2 := fact375 n; have f3 := fact386 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 1) : False := by
  have f0 := fact387 h; have f1 := fact370 h; have f2 := fact371 h; have f3 := fact388 h
  have f4 := fact389 h; have f5 := fact372 h; have f6 := fact373 h; have f7 := fact374 h
  have f8 := fact384 h; have f9 := fact385 h; have f10 := fact390 n; have f11 := fact391 n
  have f12 := fact380 n; have f13 := fact392 q; have f14 := fact393 q; have f15 := fact394 q
  have f16 := fact395 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 2) : False := by
  have f0 := fact370 h; have f1 := fact371 h; have f2 := fact388 h; have f3 := fact372 h
  have f4 := fact373 h; have f5 := fact384 h; have f6 := fact396 n; have f7 := fact386 q
  have f8 := fact397 q; have f9 := fact398 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 3) : False := by
  have f0 := fact387 h; have f1 := fact370 h; have f2 := fact371 h; have f3 := fact388 h
  have f4 := fact372 h; have f5 := fact373 h; have f6 := fact374 h; have f7 := fact384 h
  have f8 := fact385 h; have f9 := fact383 n; have f10 := fact399 n; have f11 := fact400 n
  have f12 := fact386 q; have f13 := fact401 q; have f14 := fact402 q; have f15 := fact397 q
  have f16 := fact403 q; have f17 := fact404 q; have f18 := fact392 q; have f19 := fact398 q
  have f20 := fact395 q; have f21 := fact405 q; have f22 := fact406 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 0) : False := by
  have f0 := fact388 h; have f1 := fact379 h; have f2 := fact372 h; have f3 := fact373 h
  have f4 := fact375 n; have f5 := fact407 q; have f6 := fact408 q; have f7 := fact409 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 1) : False := by
  have f0 := fact370 h; have f1 := fact371 h; have f2 := fact388 h; have f3 := fact372 h
  have f4 := fact373 h; have f5 := fact374 h; have f6 := fact390 n; have f7 := fact410 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 2) : False := by
  have f0 := fact370 h; have f1 := fact371 h; have f2 := fact388 h; have f3 := fact372 h
  have f4 := fact373 h; have f5 := fact374 h; have f6 := fact396 n; have f7 := fact407 q
  have f8 := fact410 q; have f9 := fact408 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 3) : False := by
  have f0 := fact387 h; have f1 := fact370 h; have f2 := fact388 h; have f3 := fact372 h
  have f4 := fact374 h; have f5 := fact385 h; have f6 := fact411 h; have f7 := fact383 n
  have f8 := fact400 n; have f9 := fact412 q; have f10 := fact408 q; have f11 := fact409 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 0) : False := by
  have f0 := fact370 h; have f1 := fact371 h; have f2 := fact388 h; have f3 := fact372 h
  have f4 := fact373 h; have f5 := fact374 h; have f6 := fact375 n; have f7 := fact413 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 1) : False := by
  have f0 := fact388 h; have f1 := fact379 h; have f2 := fact372 h; have f3 := fact373 h
  have f4 := fact390 n; have f5 := fact414 q; have f6 := fact415 q; have f7 := fact416 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 2) : False := by
  have f0 := fact370 h; have f1 := fact371 h; have f2 := fact372 h; have f3 := fact373 h
  have f4 := fact374 h; have f5 := fact396 n; have f6 := fact413 q; have f7 := fact414 q
  have f8 := fact415 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 3) : False := by
  have f0 := fact371 h; have f1 := fact388 h; have f2 := fact379 h; have f3 := fact372 h
  have f4 := fact373 h; have f5 := fact383 n; have f6 := fact416 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r false 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m02_0_0 h q n
    · exact cell_m02_0_1 h q n
    · exact cell_m02_0_2 h q n
    · exact cell_m02_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m02_1_0 h q n
    · exact cell_m02_1_1 h q n
    · exact cell_m02_1_2 h q n
    · exact cell_m02_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m02_2_0 h q n
    · exact cell_m02_2_1 h q n
    · exact cell_m02_2_2 h q n
    · exact cell_m02_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m02_3_0 h q n
    · exact cell_m02_3_1 h q n
    · exact cell_m02_3_2 h q n
    · exact cell_m02_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 0) : False := by
  have f0 := fact417 h; have f1 := fact418 h; have f2 := fact419 h; have f3 := fact420 h
  have f4 := fact421 h; have f5 := fact422 n; have f6 := fact423 q; have f7 := fact424 q
  have f8 := fact425 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 1) : False := by
  have f0 := fact426 h; have f1 := fact418 h; have f2 := fact427 h; have f3 := fact420 h
  have f4 := fact421 h; have f5 := fact428 h; have f6 := fact429 h; have f7 := fact430 n
  have f8 := fact431 n; have f9 := fact432 q; have f10 := fact424 q; have f11 := fact425 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 2) : False := by
  have f0 := fact426 h; have f1 := fact418 h; have f2 := fact420 h; have f3 := fact421 h
  have f4 := fact428 h; have f5 := fact433 n; have f6 := fact434 n; have f7 := fact432 q
  have f8 := fact424 q; have f9 := fact425 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 3) : False := by
  have f0 := fact417 h; have f1 := fact418 h; have f2 := fact419 h; have f3 := fact420 h
  have f4 := fact421 h; have f5 := fact435 n; have f6 := fact423 q; have f7 := fact432 q
  have f8 := fact425 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 0) : False := by
  have f0 := fact436 h; have f1 := fact437 h; have f2 := fact422 n; have f3 := fact438 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 1) : False := by
  have f0 := fact439 h; have f1 := fact417 h; have f2 := fact426 h; have f3 := fact418 h
  have f4 := fact427 h; have f5 := fact419 h; have f6 := fact420 h; have f7 := fact421 h
  have f8 := fact436 h; have f9 := fact440 n; have f10 := fact430 n; have f11 := fact441 q
  have f12 := fact442 q; have f13 := fact443 q; have f14 := fact444 q; have f15 := fact445 q
  have f16 := fact446 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 2) : False := by
  have f0 := fact417 h; have f1 := fact426 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact436 h; have f6 := fact447 h; have f7 := fact448 n
  have f8 := fact438 q; have f9 := fact449 q; have f10 := fact450 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 3) : False := by
  have f0 := fact439 h; have f1 := fact451 h; have f2 := fact417 h; have f3 := fact426 h
  have f4 := fact418 h; have f5 := fact427 h; have f6 := fact452 h; have f7 := fact419 h
  have f8 := fact420 h; have f9 := fact421 h; have f10 := fact436 h; have f11 := fact435 n
  have f12 := fact453 n; have f13 := fact454 q; have f14 := fact449 q; have f15 := fact455 q
  have f16 := fact456 q; have f17 := fact441 q; have f18 := fact444 q; have f19 := fact446 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 0) : False := by
  have f0 := fact417 h; have f1 := fact426 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact422 n; have f6 := fact457 q; have f7 := fact458 q
  have f8 := fact459 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 1) : False := by
  have f0 := fact426 h; have f1 := fact418 h; have f2 := fact420 h; have f3 := fact421 h
  have f4 := fact447 h; have f5 := fact440 n; have f6 := fact460 q; have f7 := fact458 q
  have f8 := fact459 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 2) : False := by
  have f0 := fact417 h; have f1 := fact426 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact420 h; have f5 := fact421 h; have f6 := fact448 n; have f7 := fact457 q
  have f8 := fact460 q; have f9 := fact458 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 3) : False := by
  have f0 := fact426 h; have f1 := fact418 h; have f2 := fact420 h; have f3 := fact421 h
  have f4 := fact453 n; have f5 := fact461 q; have f6 := fact458 q; have f7 := fact459 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 0) : False := by
  have f0 := fact426 h; have f1 := fact418 h; have f2 := fact420 h; have f3 := fact421 h
  have f4 := fact422 n; have f5 := fact462 q; have f6 := fact463 q; have f7 := fact464 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 1) : False := by
  have f0 := fact417 h; have f1 := fact426 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact440 n; have f6 := fact465 q; have f7 := fact463 q
  have f8 := fact464 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 2) : False := by
  have f0 := fact417 h; have f1 := fact418 h; have f2 := fact419 h; have f3 := fact420 h
  have f4 := fact421 h; have f5 := fact448 n; have f6 := fact462 q; have f7 := fact465 q
  have f8 := fact463 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 3) : False := by
  have f0 := fact417 h; have f1 := fact426 h; have f2 := fact418 h; have f3 := fact419 h
  have f4 := fact421 h; have f5 := fact435 n; have f6 := fact464 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r true 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m10_0_0 h q n
    · exact cell_m10_0_1 h q n
    · exact cell_m10_0_2 h q n
    · exact cell_m10_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m10_1_0 h q n
    · exact cell_m10_1_1 h q n
    · exact cell_m10_1_2 h q n
    · exact cell_m10_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m10_2_0 h q n
    · exact cell_m10_2_1 h q n
    · exact cell_m10_2_2 h q n
    · exact cell_m10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m10_3_0 h q n
    · exact cell_m10_3_1 h q n
    · exact cell_m10_3_2 h q n
    · exact cell_m10_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 0) : False := by
  have f0 := fact466 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact469 h
  have f4 := fact470 h; have f5 := fact471 h; have f6 := fact472 n; have f7 := fact473 q
  have f8 := fact474 q; have f9 := fact475 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 1) : False := by
  have f0 := fact467 h; have f1 := fact476 h; have f2 := fact469 h; have f3 := fact471 h
  have f4 := fact477 h; have f5 := fact478 h; have f6 := fact479 n; have f7 := fact480 n
  have f8 := fact473 q; have f9 := fact481 q; have f10 := fact474 q; have f11 := fact475 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 2) : False := by
  have f0 := fact467 h; have f1 := fact476 h; have f2 := fact469 h; have f3 := fact471 h
  have f4 := fact477 h; have f5 := fact482 n; have f6 := fact483 n; have f7 := fact473 q
  have f8 := fact481 q; have f9 := fact474 q; have f10 := fact475 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 3) : False := by
  have f0 := fact484 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact485 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact471 h; have f7 := fact486 n
  have f8 := fact473 q; have f9 := fact481 q; have f10 := fact475 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 0) : False := by
  have f0 := fact487 h; have f1 := fact488 h; have f2 := fact472 n; have f3 := fact489 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 1) : False := by
  have f0 := fact484 h; have f1 := fact466 h; have f2 := fact467 h; have f3 := fact468 h
  have f4 := fact476 h; have f5 := fact469 h; have f6 := fact470 h; have f7 := fact471 h
  have f8 := fact487 h; have f9 := fact490 h; have f10 := fact491 n; have f11 := fact479 n
  have f12 := fact492 q; have f13 := fact493 q; have f14 := fact494 q; have f15 := fact495 q
  have f16 := fact496 q; have f17 := fact497 q; have f18 := fact498 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 2) : False := by
  have f0 := fact466 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact476 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact471 h; have f7 := fact487 h
  have f8 := fact499 n; have f9 := fact500 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 3) : False := by
  have f0 := fact466 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact476 h
  have f4 := fact485 h; have f5 := fact469 h; have f6 := fact470 h; have f7 := fact471 h
  have f8 := fact487 h; have f9 := fact486 n; have f10 := fact501 n; have f11 := fact502 q
  have f12 := fact493 q; have f13 := fact503 q; have f14 := fact496 q; have f15 := fact498 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 0) : False := by
  have f0 := fact484 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact476 h
  have f4 := fact485 h; have f5 := fact469 h; have f6 := fact470 h; have f7 := fact472 n
  have f8 := fact504 q; have f9 := fact505 q; have f10 := fact506 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 1) : False := by
  have f0 := fact466 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact476 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact471 h; have f7 := fact491 n
  have f8 := fact507 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 2) : False := by
  have f0 := fact484 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact476 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact471 h; have f7 := fact499 n
  have f8 := fact504 q; have f9 := fact507 q; have f10 := fact505 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 3) : False := by
  have f0 := fact467 h; have f1 := fact468 h; have f2 := fact476 h; have f3 := fact485 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact501 n; have f7 := fact508 q
  have f8 := fact505 q; have f9 := fact506 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 0) : False := by
  have f0 := fact466 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact476 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact471 h; have f7 := fact472 n
  have f8 := fact509 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 1) : False := by
  have f0 := fact484 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact476 h
  have f4 := fact485 h; have f5 := fact469 h; have f6 := fact470 h; have f7 := fact491 n
  have f8 := fact510 q; have f9 := fact511 q; have f10 := fact512 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 2) : False := by
  have f0 := fact466 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact476 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact471 h; have f7 := fact487 h
  have f8 := fact499 n; have f9 := fact511 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 3) : False := by
  have f0 := fact484 h; have f1 := fact467 h; have f2 := fact468 h; have f3 := fact476 h
  have f4 := fact469 h; have f5 := fact470 h; have f6 := fact486 n; have f7 := fact512 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r true 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m11_0_0 h q n
    · exact cell_m11_0_1 h q n
    · exact cell_m11_0_2 h q n
    · exact cell_m11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m11_1_0 h q n
    · exact cell_m11_1_1 h q n
    · exact cell_m11_1_2 h q n
    · exact cell_m11_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m11_2_0 h q n
    · exact cell_m11_2_1 h q n
    · exact cell_m11_2_2 h q n
    · exact cell_m11_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m11_3_0 h q n
    · exact cell_m11_3_1 h q n
    · exact cell_m11_3_2 h q n
    · exact cell_m11_3_3 h q n

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 0) : False := by
  have f0 := fact513 h; have f1 := fact514 h; have f2 := fact515 h; have f3 := fact516 h
  have f4 := fact517 h; have f5 := fact518 n; have f6 := fact519 q; have f7 := fact520 q
  have f8 := fact521 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 1) : False := by
  have f0 := fact513 h; have f1 := fact522 h; have f2 := fact523 h; have f3 := fact515 h
  have f4 := fact516 h; have f5 := fact517 h; have f6 := fact524 h; have f7 := fact525 h
  have f8 := fact526 n; have f9 := fact527 n; have f10 := fact519 q; have f11 := fact528 q
  have f12 := fact520 q; have f13 := fact521 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 2) : False := by
  have f0 := fact514 h; have f1 := fact523 h; have f2 := fact515 h; have f3 := fact516 h
  have f4 := fact529 n; have f5 := fact528 q; have f6 := fact520 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 3) : False := by
  have f0 := fact513 h; have f1 := fact514 h; have f2 := fact515 h; have f3 := fact516 h
  have f4 := fact517 h; have f5 := fact530 n; have f6 := fact519 q; have f7 := fact528 q
  have f8 := fact521 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 0) : False := by
  have f0 := fact531 h; have f1 := fact532 h; have f2 := fact518 n; have f3 := fact533 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 1) : False := by
  have f0 := fact534 h; have f1 := fact513 h; have f2 := fact514 h; have f3 := fact522 h
  have f4 := fact515 h; have f5 := fact516 h; have f6 := fact517 h; have f7 := fact531 h
  have f8 := fact535 n; have f9 := fact526 n; have f10 := fact536 q; have f11 := fact537 q
  have f12 := fact538 q; have f13 := fact539 q; have f14 := fact540 q; have f15 := fact541 q
  have f16 := fact542 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 2) : False := by
  have f0 := fact514 h; have f1 := fact522 h; have f2 := fact523 h; have f3 := fact515 h
  have f4 := fact516 h; have f5 := fact531 h; have f6 := fact543 h; have f7 := fact544 n
  have f8 := fact533 q; have f9 := fact545 q; have f10 := fact546 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 3) : False := by
  have f0 := fact534 h; have f1 := fact513 h; have f2 := fact514 h; have f3 := fact522 h
  have f4 := fact547 h; have f5 := fact515 h; have f6 := fact516 h; have f7 := fact517 h
  have f8 := fact531 h; have f9 := fact532 h; have f10 := fact543 h; have f11 := fact530 n
  have f12 := fact548 n; have f13 := fact549 n; have f14 := fact550 q; have f15 := fact536 q
  have f16 := fact539 q; have f17 := fact542 q; have f18 := fact551 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 0) : False := by
  have f0 := fact513 h; have f1 := fact514 h; have f2 := fact522 h; have f3 := fact515 h
  have f4 := fact516 h; have f5 := fact518 n; have f6 := fact552 q; have f7 := fact553 q
  have f8 := fact554 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 1) : False := by
  have f0 := fact513 h; have f1 := fact522 h; have f2 := fact515 h; have f3 := fact517 h
  have f4 := fact535 n; have f5 := fact555 q; have f6 := fact553 q; have f7 := fact554 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 2) : False := by
  have f0 := fact513 h; have f1 := fact514 h; have f2 := fact522 h; have f3 := fact515 h
  have f4 := fact516 h; have f5 := fact517 h; have f6 := fact544 n; have f7 := fact552 q
  have f8 := fact555 q; have f9 := fact553 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 3) : False := by
  have f0 := fact534 h; have f1 := fact513 h; have f2 := fact547 h; have f3 := fact515 h
  have f4 := fact532 h; have f5 := fact549 n; have f6 := fact556 q; have f7 := fact553 q
  have f8 := fact554 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 0) : False := by
  have f0 := fact513 h; have f1 := fact522 h; have f2 := fact515 h; have f3 := fact517 h
  have f4 := fact518 n; have f5 := fact557 q; have f6 := fact558 q; have f7 := fact559 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 1) : False := by
  have f0 := fact513 h; have f1 := fact514 h; have f2 := fact522 h; have f3 := fact515 h
  have f4 := fact516 h; have f5 := fact535 n; have f6 := fact560 q; have f7 := fact558 q
  have f8 := fact559 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 2) : False := by
  have f0 := fact513 h; have f1 := fact514 h; have f2 := fact515 h; have f3 := fact516 h
  have f4 := fact517 h; have f5 := fact544 n; have f6 := fact557 q; have f7 := fact560 q
  have f8 := fact558 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 3) : False := by
  have f0 := fact514 h; have f1 := fact522 h; have f2 := fact523 h; have f3 := fact515 h
  have f4 := fact516 h; have f5 := fact530 n; have f6 := fact559 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false i.val).contains r true 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) false 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m12_0_0 h q n
    · exact cell_m12_0_1 h q n
    · exact cell_m12_0_2 h q n
    · exact cell_m12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m12_1_0 h q n
    · exact cell_m12_1_1 h q n
    · exact cell_m12_1_2 h q n
    · exact cell_m12_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m12_2_0 h q n
    · exact cell_m12_2_1 h q n
    · exact cell_m12_2_2 h q n
    · exact cell_m12_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m12_3_0 h q n
    · exact cell_m12_3_1 h q n
    · exact cell_m12_3_2 h q n
    · exact cell_m12_3_3 h q n

/-- **The pieces of the short L entry of sign `-` lie in the Q slot** at a `1` exit, in register
coordinates. -/
theorem arith : Arith true false := by
  intro r prev par sec h sign m lat i hc
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  · exact case_p00 ⟨h,m,lat⟩ i hc
  · exact case_p01 ⟨h,m,lat⟩ i hc
  · exact case_p02 ⟨h,m,lat⟩ i hc
  · exact case_p10 ⟨h,m,lat⟩ i hc
  · exact case_p11 ⟨h,m,lat⟩ i hc
  · exact case_p12 ⟨h,m,lat⟩ i hc
  · exact case_m00 ⟨h,m,lat⟩ i hc
  · exact case_m01 ⟨h,m,lat⟩ i hc
  · exact case_m02 ⟨h,m,lat⟩ i hc
  · exact case_m10 ⟨h,m,lat⟩ i hc
  · exact case_m11 ⟨h,m,lat⟩ i hc
  · exact case_m12 ⟨h,m,lat⟩ i hc

end FLatticePaper.Tiles.LSlotTestsOneMinus
